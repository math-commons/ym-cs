// Finite Wilson bubble and centered comparison for the mixed clover.
// See docs/continuum/ODD-COEFFICIENT.md for normalization and conventions.
// The numerical calculation is Gaussian. It does not evaluate the interacting remainder.
#include <algorithm>
#include <array>
#include <cmath>
#include <iomanip>
#include <iostream>
#include <stdexcept>
#include <utility>
#include <vector>

namespace {
using Index = std::array<int, 3>;
using Vec = std::array<double, 3>;
const double pi = std::acos(-1.0);
double sq(double x) { return x*x; }
double product(Vec x) { return x[0]*x[1]*x[2]; }
int flat(int d, Index x) { return (x[0]*d+x[1])*d+x[2]; }
int mult(int h, int k) { return (k == 0 || k == h) ? 1 : 2; }

template <class F> void cube(int d, F f) {
    for (int i=0; i<d; ++i)
        for (int j=0; j<d; ++j)
            for (int k=0; k<d; ++k) f(Index{i,j,k});
}

struct Grid {
    int d;
    std::vector<double> a;
    explicit Grid(int d) : d(d), a(d*d*d) {}
    double &operator()(Index x) { return a[flat(d,x)]; }
    double operator()(Index x) const { return a[flat(d,x)]; }
};

// Rotate axes after each one-dimensional transform. Output is back in
// original order after three passes. Matrices include all multiplicities.
Grid transform(Grid f, bool anti) {
    const int d=f.d, h=d-1;
    std::vector<double> m(d*d);
    for (int i=0; i<d; ++i) for (int j=0; j<d; ++j) {
        if (anti)
            m[i*d+j] = (j==h || i==h) ? 0 : std::cos(pi*i*(j+.5)/h)/h;
        else
            m[i*d+j] = mult(h,j)*std::cos(pi*i*j/h);
    }
    for (int pass=0; pass<3; ++pass) {
        Grid t(d);
        for (int row=0; row<d*d; ++row) for (int i=0; i<d; ++i) {
            double s=0;
            for (int j=0; j<d; ++j) s+=m[i*d+j]*f.a[row*d+j];
            t.a[i*d*d+row]=s;
        }
        f.a.swap(t.a);
    }
    return f;
}

// Multiplication by cos(p_i) on the half-shifted momentum grid.
// Fourier coefficients are even, antiperiodic and zero on the half-period face.
Grid cosine(const Grid &f, int i) {
    Grid t(f.d);
    cube(f.d,[&](Index x) {
        if (x[i]==f.d-1) return;
        Index y=x, z=x;
        y[i]=std::abs(x[i]-1);
        z[i]+=1;
        t(x)=(f(y)+f(z))/2;
    });
    return t;
}

Grid wilson(int N) {
    const int h=N/2, d=h+1;
    std::vector<double> c(h);
    for (int i=0;i<h;++i) c[i]=std::cos(pi*(i+.5)/h);
    Grid inv(d);
    cube(h,[&](Index x) {
        const double a=1-c[x[0]], b=1-c[x[1]], t=1-c[x[2]];
        inv(x)=1/(1+2*(a*b+b*t+t*a));
    });
    std::vector<Grid> f;
    f.push_back(transform(std::move(inv),true));
    for (int mask=1;mask<=7;++mask) {
        int i=0;
        while (!(mask & (1<<i))) ++i;
        f.push_back(cosine(f[mask^(1<<i)],i));
    }
    Grid result(d);
    for (int omitted=-1; omitted<3; ++omitted) {
        const int mask=omitted<0 ? 7 : 7^(1<<omitted);
        Grid cross(d);
        for (int part=0;part<8;++part) if ((part & mask)==part) {
            for (int j=0;j<d*d*d;++j)
                cross.a[j]+=f[part].a[j]*f[mask^part].a[j];
        }
        Grid terms=transform(std::move(cross),false);
        cube(d,[&](Index x) {
            const double w=omitted<0 ? -1 : sq(std::cos(pi*x[omitted]/N));
            result(x)+=w*terms(x);
        });
    }
    return result;
}

// Independent implementation of the unsimplified spin numerator.
struct Spin { double a, M; Vec c,b; };
double direct_error(int N,const Grid &result) {
    std::vector<Spin> p(N*N*N);
    cube(N,[&](Index x) {
        Spin &v=p[flat(N,x)];
        v.a=2;
        for (int i=0;i<3;++i) {
            double u=2*pi*(x[i]+.5)/N;
            v.c[i]=std::cos(u); v.b[i]=std::sin(u); v.a-=v.c[i];
        }
        v.M=sq(v.a)+sq(v.b[0])+sq(v.b[1])+sq(v.b[2]);
    });
    double err=0;
    cube(N,[&](Index k) {
        long double sum=0;
        cube(N,[&](Index x) {
            Index r=x;
            for (int i=0;i<3;++i) r[i]=(x[i]+k[i])%N;
            const auto &v=p[flat(N,x)], &w=p[flat(N,r)];
            Vec c;
            for (int i=0;i<3;++i) c[i]=(v.c[i]+w.c[i])/2;
            double num=v.a*product(c);
            for (int i=0;i<3;++i)
                num-=v.b[i]*(v.b[i]+w.b[i])/2*c[(i+1)%3]*c[(i+2)%3];
            sum+=-4*num/(v.M*w.M);
        });
        for (int &i:k) i=std::min(i,N-i);
        err=std::max(err,std::abs(double(sum/(N*N*N))-result(k)));
    });
    return err;
}

// Check the three-dimensional Fourier line against a separate formula
// with time summed by the periodic one-dimensional Green function.
struct Line { double E, K, KW; };
Line line(int N,int n,const Grid &a) {
    const int h=N/2;
    long double E=0, K=0, KW=0;
    const double t=double(n)/N;
    long double e=-t*t*t, k=t*t*(.5-t);
    std::vector<double> om(h+1),f(h+1),cs(h+1),ss(h+1);
    for (int i=0;i<=h;++i) {
        const double q=2*pi*i/N;
        om[i]=4*sq(std::sin(q/2)); f[i]=1-om[i]/4;
        cs[i]=std::cos(n*q); ss[i]=std::sin(n*q)*std::sin(q);
    }
    cube(h+1,[&](Index x) {
        const int i=x[0], j=x[1], z=x[2];
        if (i+j+z==0) return;
        const double w=(mult(h,i)*mult(h,j)*mult(h,z))/(om[i]+om[j]+om[z]);
        E+=w*cs[z]*f[j]*f[z]*(om[j]+om[z]);
        K+=w*ss[z]*f[i]*f[j]*f[z];
        KW+=w*ss[z]*a(x);
    });
    E*=t*t*t; K*=t*t/N; KW*=t*t/N;
    for (int i=0;i<=h;++i) for (int j=0;j<=h;++j) if (i+j) {
        const double s=om[i]+om[j], r=2*std::asinh(std::sqrt(s)/2);
        const double u=std::exp(-n*r), v=std::exp(-(N-n)*r);
        const double w=mult(h,i)*mult(h,j)*t*t*(1+s/4)/(-std::expm1(-N*r));
        e-=w*n*om[i]*f[j]*(u+v)/std::sqrt(s*(s+4));
        k+=w*f[i]*f[j]*(u-v)/2;
    }
    if (!(std::abs(E-e)<2e-9L && std::abs(K-k)<2e-9L))
        throw std::runtime_error("Green function and Fourier lines disagree");
    return {double(e),double(k),double(KW)};
}

// Fixed separation t = 1/m after mesh refinement. Use square cutoffs
// |q_i| <= radius/t on the two transverse Fourier indices.
std::pair<double,double> refined(int m, int radius) {
    const double t=1.0/m;
    long double e=-t*t*t, k=t*t*(.5-t);
    for (int i=0; i<=radius*m; ++i) for (int j=0; j<=radius*m; ++j) {
        if (i+j==0) continue;
        const double x=2*pi*t*i, y=2*pi*t*j, r=std::sqrt(x*x+y*y);
        const double u=std::exp(-r), v=std::exp(-(m-1)*r);
        const double w=t*t*(i ? 2 : 1)*(j ? 2 : 1)/(-2*std::expm1(-m*r));
        e-=w*x*x*(u+v)/r;
        k+=w*(u-v);
    }
    return {double(e),double(k)};
}
} // namespace

int main() {
    const double target=-3/(32*pi*pi*pi);
    std::cout<<std::setprecision(12)<<"# target "<<target<<"\n"
             <<"# N n N/n slope_N E K model/g Wilson/g relative_to_target\n";
    for (int N:{8,16,32,64,128,256}) {
        const auto a=wilson(N);
        if (N<=16) {
            const auto err=direct_error(N,a);
            std::cout<<"# all-momentum direct check N="<<N<<" max_error="<<err<<"\n";
            if (!(err<1e-12)) throw std::runtime_error("Wilson bubble check failed");
        }
        if (N>=64 && !(std::abs(a({0,0,0})-1/pi)<1e-11))
            throw std::runtime_error("slope check failed");
        for (int n=2;n<=N/8;n*=2) {
            const auto b=line(N,n,a);
            const double model=1.5*b.E*b.K/pi, full=1.5*b.E*b.KW;
            if (!(b.E<0 && b.K>0 && full<0)) throw std::runtime_error("sign check failed");
            std::cout<<N<<" "<<n<<" "<<N/n<<" "<<a({0,0,0})<<" "<<b.E<<" "
                     <<b.K<<" "<<model<<" "<<full<<" "<<full/target<<"\n";
        }
    }
    std::cout<<"# mesh limit: N/n E K model/g relative_to_target\n";
    for (int m:{8,16,32,64,128}) {
        const auto [e,k]=refined(m,8);
        const auto [e2,k2]=refined(m,10);
        const double response=1.5*e*k/pi;
        if (!(std::abs(e2-e)<1e-12 && std::abs(k2-k)<1e-12 && e<0 && k>0))
            throw std::runtime_error("transverse sum check failed");
        if (m==128 && !(std::abs(response/target-1)<1e-5))
            throw std::runtime_error("short-distance check failed");
        std::cout<<m<<" "<<e<<" "<<k<<" "<<response<<" "<<response/target<<"\n";
    }
}
