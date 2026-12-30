"""Reproduce the rational sign tests in the proof of the endpoint estimate.

Run with Python 3 and SymPy. No external data or floating-point input is
used. A failed sign test raises an exception reporting the uncovered box.
"""
from collections import Counter
from functools import lru_cache
from math import comb
from sympy import Poly, Rational as Q, cancel, symbols

x, y = symbols("x y")
tally = Counter()


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def polynomial(expr):
    return Poly(cancel(expr), x, y, domain="QQ")


@lru_cache(maxsize=None)
def change(lo, hi, degree, power):
    """Coefficients of (lo + hi*z)^power (1+z)^(degree-power)."""
    col = [0] * (degree + 1)
    for j in range(power + 1):
        term = comb(power, j) * lo**(power - j) * hi**j
        for k in range(degree - power + 1):
            col[j + k] += term * comb(degree - power, k)
    return col


def sign(poly, box, positive=True):
    if poly.is_zero:
        return not positive
    (l, h), (b, t) = box
    m, n = poly.degree_list()
    mat = [[0] * (n + 1) for _ in range(m + 1)]
    for (i, j), c in poly.terms():
        for k, a in enumerate(change(l, h, m, i)):
            mat[k][j] += c * a
    for row in mat:
        z = [0] * (n + 1)
        for j, c in enumerate(row):
            if c:
                for k, a in enumerate(change(b, t, n, j)):
                    z[k] += c * a
        if positive and min(z) <= 0 or not positive and max(z) > 0:
            return False
    return True


def certify(name, expr, box, limit, condition=1):
    target, guard = map(polynomial, (expr, condition))

    def visit(rect, depth):
        if sign(guard, rect, positive=False):
            tally["outside"] += 1
        elif sign(target, rect):
            tally[(name, depth)] += 1
        else:
            require(depth < limit, (name, rect, "depth", depth))
            (l, h), (b, t) = rect
            mid, cen = (l + h) / 2, (b + t) / 2
            for i in [(l, mid), (mid, h)]:
                for j in [(b, cen), (cen, t)]:
                    visit((i, j), depth + 1)

    visit(tuple(tuple(map(Q, r)) for r in box), 0)


def A(t):
    return t * (1 - t)


def d(t):
    return 2 * A(t) * (2 * t - 1)


def enclose(p):
    """Bounds on F_0(p) from the series for atanh through degree 23."""
    def series(z):
        return sum(z**i / i for i in range(1, 24, 2))
    j, v = 0, p / (1 - p)
    while v < 1:
        j, v = j - 1, v * 2
    while v >= 2:
        j, v = j + 1, v / 2
    center = 1 - 2*p + series((v-1)/(v+1)) + j*series(Q(1, 3))
    rad = (1 + abs(j)) * Q(9, 8 * 25 * 3**25)
    return center - rad, center + rad


def small():
    coeff = [-4, 85, -357, 340, -64]
    points = [Q(1, 33), Q(1, 9), Q(1, 3), Q(2, 3), Q(8, 9)]
    exponents = [-5, -3, -1, 1, 3]
    require(all(t/(1-t) == Q(2)**j for t, j in zip(points, exponents)),
            "odds")
    lhs = sum(c*t/(t+(1-t)*x) for c, t in zip(coeff, points))
    rhs = 1445850*x**3/((1+32*x)*(1+8*x)*(1+2*x)*(2+x)*(8+x))
    require(cancel(lhs-rhs) == 0 and sum(coeff) == 0, "linear functional")
    require(all(abs(d(t)) <= Q(1, 4) for t in points), "error budget")
    require(sum(abs(c) for c in coeff) == 850, "coefficient norm")
    require(sum(c*j for c, j in zip(coeff, exponents)) == 270, "log term")
    require(sum(c*(1-2*t) for c, t in zip(coeff, points)) == -Q(11900,99),
            "constant term")
    require(85/(points[1]-Q(3,2000))+340/(points[3]-Q(3,2000)) < 1300,
            "probe distance")


# u_min, u_max, s_min, s_max, xi, eta, lambda
WINDOWS = """
.0015 .006 0 .08 .35 .74 17
.006 .015 0 .13 .30 .72 15
.015 .03 0 .15 .25 .70 15
.015 .03 .15 .18 .25 .68 16
.03 .05 0 .18 .20 .68 20
.03 .05 .18 .22 .20 .64 23
.05 .07 0 .18 .18 .68 25
.05 .07 .18 .20 .18 .66 27
.05 .07 .20 .22 .18 .64 29
.05 .07 .22 .24 .18 .62 31
.05 .07 .24 .26 .18 .62 31
"""


def intermediate():
    u, s = x, y
    w = symbols("w")
    prev, end = Q(".0015"), Q(0)
    right = prev
    for row in WINDOWS.strip().splitlines():
        l, h, b, t, xi, eta, lam = map(Q, row.split())
        if l != prev:
            require(l == right and end**2 >= A(right), "u coverage")
            prev, end = l, Q(0)
        require((b == end and b < t and (b == 0 or h == right)), "s coverage")
        right, end = h, t
        zeta, mu = 1 - t, (l + h) / 2
        require(0 < l < h < xi < eta < zeta < 1, "window order")
        X = ((1-zeta)*(eta-xi)/((1-eta)*(zeta-xi))
             * (1-lam*u*(zeta-eta)*(xi-u))**2)
        Y = ((1-xi)*(zeta-eta)/((1-eta)*(zeta-xi))
             * (1+lam*u*(eta-xi)*(zeta-u))**2)
        Z = lam**2*u*(zeta-eta)*(eta-xi)*(xi-u)*(zeta-u)*(eta-u)/(1-eta)
        # Verify the square completion as a rational identity in u and w.
        alpha, sigma, nu = (u*(1-t)/(t-u) for t in (xi, eta, zeta))
        r = lam*(xi-u)*(eta-u)*(zeta-u)/(1-u)
        lhs = 1/(w+sigma)+Z-X/(w+nu)-Y/(w+alpha)
        rhs = (w*(sigma-nu)*(alpha-sigma)*(1-r*(w+sigma))**2
               / (sigma*(w+nu)*(w+sigma)*(w+alpha)))
        require(cancel(lhs-rhs) == 0, "square completion")
        require(xi < Q(1, 2) < eta and lam > 0, "probe signs")
        tangent = enclose(mu)[1] + (1/(2*A(mu))-2)*(u-mu)
        G = (eta-u)*(X*enclose(zeta)[0] + Y*enclose(xi)[0] - enclose(eta)[1]
                     - (X+Y-1)*tangent - Z*(Q(1,2)-2*A(u)))
        H = (eta-u)*(d(eta)-X*d(zeta)/(1+A(zeta)/4)-Y*d(xi))
        box = [(l, h), (b, t)]
        certify("middle G", A(u)*(G-s+A(u))+s**3*(1-s), box, 1)
        certify("middle H", Q(1,4)-H, box, 1)
    require(right == Q(".07") and end**2 >= A(right), "final window")


def large():
    a, r = x, y
    c = Q(3,10)
    d0, h0 = 1-a**2, 1-r+r**2
    H0 = a**2*h0
    E = Q(5,3)-Q(5,9)*H0-a+a*r
    kap = a*(1+r)*E/4
    tau = a**3*(1-r**2)*(2*r-a*(1+r**2))/(4*d0)
    Z = (1-r)*(2*r-a*(1+r**2))/(d0*E)
    b = (5-2*a**2)/(15*d0)
    gap = 1-Z/6-(1+a)*(1+a*r)*(b*h0+Z*(1-H0)/2)
    certify("probe below .50", d0*E*gap, [(0, ".5"), (0, 1)], 0)
    certify("probe below .72", d0*E*gap, [(".5", ".72"), (0, 1)], 4, c-a*r)
    N = 40-50*a**2+13*a**4
    R = a**3*(280-182*a**2+a**4)/(21*N)
    # f'(a) = a^2/(1-a^2) for f(a) = atanh(a)-a.
    diff = 248-298*a**2-13*a**4
    require(cancel(7*d0*N**2*(R.diff(a)-a**2/d0)-a**8*diff) == 0
            and diff.subs(a, Q(".86")) > 0, "rational majorant")
    require(cancel(315*d0*N*(a**3*b-R)-a**7*(720-531*a**2)) == 0,
            "comparison of majorants")
    require(R.subs(a,c) < Q(1,100), "rational bound")
    e = lambda z: z*(1-z**2)/2
    n = 2*a+c-a**3
    for lo, hi, Y, L, den in [
        (".50", ".62", a**2*(a+c)/((1+a)*(1+c)),
         (a+c)/(6*(1+a)*(1+c)), 1+a),
        (".62", ".86", a**3*(a+c)/n, a*(a+c)*d0*(3*a**2-1)/n, n),
    ]:
        U = (a+c)*(Y-R-Q(1,100))/2
        V = (a+c)*(L+e(a)+e(c))/2
        for name, expr in [("U-tau", U-tau), ("kappa U-tau V", kap*U-tau*V)]:
            certify(name, 84*d0*N*den*expr, [(lo, hi), (0, 1)], 3, a*r-c)


if __name__ == "__main__":
    small()
    intermediate()
    large()
    print("All rational sign tests passed. Leaf counts:", dict(tally))
