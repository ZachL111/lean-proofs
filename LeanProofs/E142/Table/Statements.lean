import LeanProofs.Common.APFree
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base


namespace LeanProofs.E142.Table

/-- `lg = log₂`. -/
noncomputable def lg (x : ℝ) : ℝ := Real.logb 2 x

/-- The record form: `r_k(N) ≥ N · 2^{-(C+o(1)) (lg N)^{1/n}}`, with the `o(1)` made explicit. -/
def Record (k n : ℕ) (C : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    (N : ℝ) * (2 : ℝ) ^ (-(C + ε) * (lg N) ^ (1 / (n : ℝ))) ≤ (r k N : ℝ)

/-- Rankin-type coefficient `n (2^{n-1} γ ∏ aⱼ)^{1/n}` from the stage losses `aⱼ = lg(1/ρ_{2^j})`. -/
noncomputable def coeff (n : ℕ) (γ : ℝ) (losses : List ℝ) : ℝ :=
  n * ((2 : ℝ) ^ (n - 1) * γ * losses.prod) ^ (1 / (n : ℝ))

/-- Coefficient `C_{3}` (power `1/2`): tower-interpolation, Theorem 1.1 (th:integer). -/
noncomputable def C3 : ℝ := coeff 2 (1) [lg (10 ^ 10 / 5805185281)]


def Record_k3 : Prop := Record 3 2 C3

/-- Coefficient `C_{4}` (power `1/2`): tower-interpolation, Theorem 1.1 (th:integer); length four by inclusion, as that theorem states. -/
noncomputable def C4 : ℝ := coeff 2 (1) [lg (10 ^ 10 / 5805185281)]


def Record_k4 : Prop := Record 4 2 C4

/-- Coefficient `C_{5}` (power `1/3`): paired-quadratic-lifts, Theorem 1. -/
noncomputable def C5 : ℝ := coeff 3 (1 / 1) [lg (3 / 2), lg (31104 / 1955) / 2]


def Record_k5 : Prop := Record 5 3 C5

/-- Coefficient `C_{6}` (power `1/3`): paired-quadratic-lifts, Theorem 1; length six by inclusion r₆ ≥ r₅. -/
noncomputable def C6 : ℝ := coeff 3 (1 / 1) [lg (3 / 2), lg (31104 / 1955) / 2]


def Record_k6 : Prop := Record 6 3 C6

/-- Coefficient `C_{7}` (power `1/3`): paired-quadratic-lifts, Theorem 1. -/
noncomputable def C7 : ℝ := coeff 3 (2 / 3) [lg (4 / 3), lg (168 / 11) / 2]

/-- Record `e142/_table/k7`: `r_{7}(N) ≥ N 2^{-(C_{7}+o(1)) (lg N)^{1/3}}`. The table value 3.8877684548 is ≥ `C_{7}` = 3.8877684547974…. -/
def Record_k7 : Prop := Record 7 3 C7

/-- Coefficient `C_{8}` (power `1/3`): symmetric-quadratic-lift, Theorem 1. -/
noncomputable def C8 : ℝ := coeff 3 (1 / 2) [lg (4 / 3), (lg (3 / 1) + lg (10 ^ 93 / (10 ^ 93 + 1)) / (4 + 4 * 10 ^ 10 + 10 ^ 20))]

/-- Record `e142/_table/k8`: `r_{8}(N) ≥ N 2^{-(C_{8}+o(1)) (lg N)^{1/3}}`. The table value 3.2872547607 is ≥ `C_{8}` = 3.2872547606891…. -/
def Record_k8 : Prop := Record 8 3 C8

/-- Coefficient `C_{9}` (power `1/4`): tier-four-lifts, Theorem 1.1 (Table tab:inputs). -/
noncomputable def C9 : ℝ := coeff 4 (1 / 1) [lg (30 / 23), lg (1080 / 367), lg (16 / 1)]

/-- Record `e142/_table/k9`: `r_{9}(N) ≥ N 2^{-(C_{9}+o(1)) (lg N)^{1/4}}`. The table value 8.3622849327 is ≥ `C_{9}` = 8.3622849326684…. -/
def Record_k9 : Prop := Record 9 4 C9

/-- Coefficient `C_{10}` (power `1/4`): tier-four-lifts, Theorem 1.1 (Table tab:inputs). -/
noncomputable def C10 : ℝ := coeff 4 (1 / 1) [lg (5 / 4), lg (90 / 31), lg (56620800 / 3610141)]

/-- Record `e142/_table/k10`: `r_{10}(N) ≥ N 2^{-(C_{10}+o(1)) (lg N)^{1/4}}`. The table value 7.9655842992 is ≥ `C_{10}` = 7.9655842991798…. -/
def Record_k10 : Prop := Record 10 4 C10

/-- Coefficient `C_{11}` (power `1/4`): tier-four-lifts, Theorem 1.1 (Table tab:inputs). -/
noncomputable def C11 : ℝ := coeff 4 (4 / 5) [lg (5 / 4), lg (1080 / 377), lg (57600 / 3923)]

/-- Record `e142/_table/k11`: `r_{11}(N) ≥ N 2^{-(C_{11}+o(1)) (lg N)^{1/4}}`. The table value 7.4642802731 is ≥ `C_{11}` = 7.4642802730958…. -/
def Record_k11 : Prop := Record 11 4 C11

/-- Coefficient `C_{12}` (power `1/4`): tier-four-lifts, Theorem 1.1 (Table tab:inputs). -/
noncomputable def C12 : ℝ := coeff 4 (4 / 5) [lg (1800 / 1441), lg (700 / 247), lg (475200 / 34217)]

/-- Record `e142/_table/k12`: `r_{12}(N) ≥ N 2^{-(C_{12}+o(1)) (lg N)^{1/4}}`. The table value 7.4004692924 is ≥ `C_{12}` = 7.4004692923658…. -/
def Record_k12 : Prop := Record 12 4 C12

/-- Coefficient `C_{13}` (power `1/4`): tier-four-lifts, Theorem 1.1 (Table tab:inputs). -/
noncomputable def C13 : ℝ := coeff 4 (2 / 3) [lg (6 / 5), lg (34650 / 12559), lg (422400 / 30629)]


def Record_k13 : Prop := Record 13 4 C13

/-- Coefficient `C_{14}` (power `1/4`): higher-k-lifts, Theorem 1.1 (Table tab:inputs). -/
noncomputable def C14 : ℝ := coeff 4 (2 / 3) [lg (6 / 5), lg (4800 / 2059), lg (38000 / 4657)]

/-- Record `e142/_table/k14`: `r_{14}(N) ≥ N 2^{-(C_{14}+o(1)) (lg N)^{1/4}}`. The table value 6.0368117378 is ≥ `C_{14}` = 6.0368117377842…. -/
def Record_k14 : Prop := Record 14 4 C14

/-- Coefficient `C_{15}` (power `1/4`): higher-k-lifts, Theorem 1.1 (Table tab:inputs). -/
noncomputable def C15 : ℝ := coeff 4 (4 / 7) [lg (20 / 17), lg (43200 / 18911), lg (9500 / 1191)]


def Record_k15 : Prop := Record 15 4 C15

/-- Coefficient `C_{16}` (power `1/4`): higher-k-lifts, Theorem 1.1 (Table tab:inputs). -/
noncomputable def C16 : ℝ := coeff 4 (1 / 2) [lg (7 / 6), lg (43200 / 18911), lg (218625 / 27658)]


def Record_k16 : Prop := Record 16 4 C16

/-- Coefficient `C_{17}` (power `1/5`): higher-k-lifts, Theorem 1.1 (Table tab:inputs). -/
noncomputable def C17 : ℝ := coeff 5 (1 / 1) [lg (7 / 6), lg (43200 / 18911), lg (3498000 / 444277), lg (256 / 1)]

/-- Record `e142/_table/k17`: `r_{17}(N) ≥ N 2^{-(C_{17}+o(1)) (lg N)^{1/5}}`. The table value 12.5844088422 is ≥ `C_{17}` = 12.584408842189…. -/
def Record_k17 : Prop := Record 17 5 C17

/-- Coefficient `C_{18}` (power `1/5`): higher-k-lifts, Theorem 1.1 (Table tab:inputs). -/
noncomputable def C18 : ℝ := coeff 5 (1 / 1) [lg (7 / 6), lg (770 / 347), lg (1000 / 131), lg (256 / 1)]

/-- Record `e142/_table/k18`: `r_{18}(N) ≥ N 2^{-(C_{18}+o(1)) (lg N)^{1/5}}`. The table value 12.4569931604 is ≥ `C_{18}` = 12.456993160388…. -/
def Record_k18 : Prop := Record 18 5 C18

/-- Coefficient `C_{19}` (power `1/5`): higher-k-lifts, Theorem 1.1 (Table tab:inputs). -/
noncomputable def C19 : ℝ := coeff 5 (8 / 9) [lg (7 / 6), lg (40320 / 18317), lg (750 / 101), lg (256 / 1)]


def Record_k19 : Prop := Record 19 5 C19

/-- Coefficient `C_{20}` (power `1/5`): higher-k-lifts, Theorem 1.1 (Table tab:inputs). -/
noncomputable def C20 : ℝ := coeff 5 (8 / 9) [lg (7 / 6), lg (1925 / 884), lg (6000 / 821), lg (256 / 1)]

/-- Record `e142/_table/k20`: `r_{20}(N) ≥ N 2^{-(C_{20}+o(1)) (lg N)^{1/5}}`. The table value 12.0565441845 is ≥ `C_{20}` = 12.056544184493…. -/
def Record_k20 : Prop := Record 20 5 C20

/-- Coefficient `C_{21}` (power `1/5`): higher-k-lifts, Theorem 1.1 (Table tab:inputs). -/
noncomputable def C21 : ℝ := coeff 5 (4 / 5) [lg (7 / 6), lg (975 / 448), lg (1500 / 209), lg (256 / 1)]


def Record_k21 : Prop := Record 21 5 C21

/-- Coefficient `C_{22}` (power `1/5`): higher-k-lifts, Theorem 1.1 (Table tab:inputs). -/
noncomputable def C22 : ℝ := coeff 5 (4 / 5) [lg (8 / 7), lg (975 / 448), lg (1500 / 209), lg (256 / 1)]

/-- Record `e142/_table/k22`: `r_{22}(N) ≥ N 2^{-(C_{22}+o(1)) (lg N)^{1/5}}`. The table value 11.4482707881 is ≥ `C_{22}` = 11.448270788094…. -/
def Record_k22 : Prop := Record 22 5 C22

/-- Coefficient `C_{23}` (power `1/5`): higher-k-lifts, Theorem 1.1 (Table tab:inputs). -/
noncomputable def C23 : ℝ := coeff 5 (8 / 11) [lg (8 / 7), lg (210 / 97), lg (1500 / 209), lg (1024000 / 4077)]

/-- Record `e142/_table/k23`: `r_{23}(N) ≥ N 2^{-(C_{23}+o(1)) (lg N)^{1/5}}`. The table value 11.2091853713 is ≥ `C_{23}` = 11.209185371264…. -/
def Record_k23 : Prop := Record 23 5 C23

/-- Coefficient `C_{24}` (power `1/5`): higher-k-lifts, Theorem 1.1 (Table tab:inputs). -/
noncomputable def C24 : ℝ := coeff 5 (8 / 11) [lg (8 / 7), lg (330 / 157), lg (144 / 25), lg (2048000 / 8777)]

/-- Record `e142/_table/k24`: `r_{24}(N) ≥ N 2^{-(C_{24}+o(1)) (lg N)^{1/5}}`. The table value 10.8328477116 is ≥ `C_{24}` = 10.832847711574…. -/
def Record_k24 : Prop := Record 24 5 C24

/-- Coefficient `C_{25}` (power `1/5`): higher-k-lifts, Theorem 1.1 (Table tab:inputs). -/
noncomputable def C25 : ℝ := coeff 5 (2 / 3) [lg (8 / 7), lg (540 / 257), lg (144 / 25), lg (1024000 / 4389)]


def Record_k25 : Prop := Record 25 5 C25

/-- Coefficient `C_{26}` (power `1/5`): higher-k-lifts, Theorem 1.1 (Table tab:inputs). -/
noncomputable def C26 : ℝ := coeff 5 (2 / 3) [lg (9 / 8), lg (2 / 1), lg (5 / 1), lg (81 / 1)]


def Record_k26 : Prop := Record 26 5 C26

/-- Coefficient `C_{27}` (power `1/5`): higher-k-lifts, Theorem 1.1 (Table tab:inputs). -/
noncomputable def C27 : ℝ := coeff 5 (8 / 13) [lg (9 / 8), lg (2 / 1), lg (5 / 1), lg (81 / 1)]


def Record_k27 : Prop := Record 27 5 C27

/-- Coefficient `C_{28}` (power `1/5`): higher-k-lifts, Theorem 1.1 (Table tab:inputs). -/
noncomputable def C28 : ℝ := coeff 5 (8 / 13) [lg (9 / 8), lg (2 / 1), lg (5 / 1), lg (81 / 1)]


def Record_k28 : Prop := Record 28 5 C28

/-- Coefficient `C_{29}` (power `1/5`): higher-k-lifts, Theorem 1.1 (Table tab:inputs). -/
noncomputable def C29 : ℝ := coeff 5 (4 / 7) [lg (9 / 8), lg (2 / 1), lg (5 / 1), lg (759375000 / 9402601)]


def Record_k29 : Prop := Record 29 5 C29

/-- Coefficient `C_{30}` (power `1/5`): higher-k-lifts, Theorem 1.1 (Table tab:inputs). -/
noncomputable def C30 : ℝ := coeff 5 (4 / 7) [lg (9 / 8), lg (2 / 1), lg (5 / 1), lg (48600000 / 601771)]


def Record_k30 : Prop := Record 30 5 C30

/-- Coefficient `C_{31}` (power `1/5`): higher-k-lifts, Theorem 1.1 (Table tab:inputs). -/
noncomputable def C31 : ℝ := coeff 5 (5 / 9) [lg (9 / 8), lg (2 / 1), lg (5 / 1), lg (243000000 / 3039721)]

/-- Record `e142/_table/k31`: `r_{31}(N) ≥ N 2^{-(C_{31}+o(1)) (lg N)^{1/5}}`. The table value 9.2921482619 is ≥ `C_{31}` = 9.2921482618899…. -/
def Record_k31 : Prop := Record 31 5 C31

/-- Coefficient `C_{32}` (power `1/5`): higher-k-lifts, Theorem 1.1 (Table tab:inputs). -/
noncomputable def C32 : ℝ := coeff 5 (1 / 2) [lg (9 / 8), lg (2 / 1), lg (5 / 1), lg (243000000 / 3039721)]


def Record_k32 : Prop := Record 32 5 C32


noncomputable def C33 : ℝ := coeff 6 (1 / 1) [lg (10 / 9), lg (1120 / 613), lg (5 / 1), lg (583200 / 7421), lg (65536 / 1)]

/-- Record `e142/_table/k33`: `r_{33}(N) ≥ N 2^{-(C_{33}+o(1)) (lg N)^{1/6}}`. The table value 18.9397751285 is ≥ `C_{33}` = 18.939775128481…. -/
def Record_k33 : Prop := Record 33 6 C33


noncomputable def C34 : ℝ := coeff 6 (1 / 1) [lg (10 / 9), lg (1120 / 613), lg (5 / 1), lg (583200 / 7421), lg (65536 / 1)]

/-- Record `e142/_table/k34`: `r_{34}(N) ≥ N 2^{-(C_{34}+o(1)) (lg N)^{1/6}}`. The table value 18.9397751285 is ≥ `C_{34}` = 18.939775128481…. -/
def Record_k34 : Prop := Record 34 6 C34


noncomputable def C35 : ℝ := coeff 6 (1 / 1) [lg (10 / 9), lg (1120 / 613), lg (5 / 1), lg (583200 / 7421), lg (65536 / 1)]

/-- Record `e142/_table/k35`: `r_{35}(N) ≥ N 2^{-(C_{35}+o(1)) (lg N)^{1/6}}`. The table value 18.9397751285 is ≥ `C_{35}` = 18.939775128481…. -/
def Record_k35 : Prop := Record 35 6 C35


noncomputable def C36 : ℝ := coeff 6 (1 / 1) [lg (10 / 9), lg (1120 / 613), lg (5 / 1), lg (583200 / 7421), lg (65536 / 1)]

/-- Record `e142/_table/k36`: `r_{36}(N) ≥ N 2^{-(C_{36}+o(1)) (lg N)^{1/6}}`. The table value 18.9397751285 is ≥ `C_{36}` = 18.939775128481…. -/
def Record_k36 : Prop := Record 36 6 C36


noncomputable def C37 : ℝ := coeff 6 (8 / 9) [lg (10 / 9), lg (1120 / 613), lg (5 / 1), lg (583200 / 7421), lg (65536 / 1)]


def Record_k37 : Prop := Record 37 6 C37


noncomputable def C38 : ℝ := coeff 6 (8 / 9) [lg (11 / 10), lg (700 / 387), lg (5 / 1), lg (583200 / 7421), lg (65536 / 1)]

/-- Record `e142/_table/k38`: `r_{38}(N) ≥ N 2^{-(C_{38}+o(1)) (lg N)^{1/6}}`. The table value 18.2126951472 is ≥ `C_{38}` = 18.212695147191…. -/
def Record_k38 : Prop := Record 38 6 C38


noncomputable def C39 : ℝ := coeff 6 (16 / 19) [lg (11 / 10), lg (700 / 387), lg (5 / 1), lg (2916000 / 37249), lg (65536 / 1)]


def Record_k39 : Prop := Record 39 6 C39


noncomputable def C40 : ℝ := coeff 6 (16 / 19) [lg (11 / 10), lg (700 / 387), lg (5 / 1), lg (2916000 / 37249), lg (65536 / 1)]


def Record_k40 : Prop := Record 40 6 C40


noncomputable def C41 : ℝ := coeff 6 (5 / 6) [lg (11 / 10), lg (700 / 387), lg (5 / 1), lg (2916000 / 37249), lg (65536 / 1)]


def Record_k41 : Prop := Record 41 6 C41


noncomputable def C42 : ℝ := coeff 6 (4 / 5) [lg (11 / 10), lg (700 / 387), lg (5 / 1), lg (2916000 / 37249), lg (65536 / 1)]

/-- Record `e142/_table/k42`: `r_{42}(N) ≥ N 2^{-(C_{42}+o(1)) (lg N)^{1/6}}`. The table value 17.8930221603 is ≥ `C_{42}` = 17.893022160297…. -/
def Record_k42 : Prop := Record 42 6 C42


noncomputable def C43 : ℝ := coeff 6 (4 / 5) [lg (11 / 10), lg (700 / 387), lg (5 / 1), lg (2916000 / 37249), lg (65536 / 1)]

/-- Record `e142/_table/k43`: `r_{43}(N) ≥ N 2^{-(C_{43}+o(1)) (lg N)^{1/6}}`. The table value 17.8930221603 is ≥ `C_{43}` = 17.893022160297…. -/
def Record_k43 : Prop := Record 43 6 C43


noncomputable def C44 : ℝ := coeff 6 (4 / 5) [lg (11 / 10), lg (1500 / 863), lg (5 / 1), lg (800 / 13), lg (65536 / 1)]


def Record_k44 : Prop := Record 44 6 C44


noncomputable def C45 : ℝ := coeff 6 (4 / 5) [lg (11 / 10), lg (1500 / 863), lg (5 / 1), lg (800 / 13), lg (65536 / 1)]


def Record_k45 : Prop := Record 45 6 C45


noncomputable def C46 : ℝ := coeff 6 (4 / 5) [lg (11 / 10), lg (1500 / 863), lg (5 / 1), lg (25 / 1), lg (65536 / 1)]


def Record_k46 : Prop := Record 46 6 C46


noncomputable def C47 : ℝ := coeff 6 (4 / 5) [lg (11 / 10), lg (1500 / 863), lg (5 / 1), lg (25 / 1), lg (65536 / 1)]


def Record_k47 : Prop := Record 47 6 C47


noncomputable def C48 : ℝ := coeff 6 (3 / 4) [lg (11 / 10), lg (10500 / 6059), lg (5 / 1), lg (25 / 1), lg (65536 / 1)]


def Record_k48 : Prop := Record 48 6 C48


noncomputable def C49 : ℝ := coeff 6 (3 / 4) [lg (11 / 10), lg (10500 / 6059), lg (5 / 1), lg (25 / 1), lg (65536 / 1)]


def Record_k49 : Prop := Record 49 6 C49


noncomputable def C50 : ℝ := coeff 6 (3 / 4) [lg (11 / 10), lg (10500 / 6059), lg (5 / 1), lg (25 / 1), lg (218700 / 37)]

/-- Record `e142/_table/k50`: `r_{50}(N) ≥ N 2^{-(C_{50}+o(1)) (lg N)^{1/6}}`. The table value 15.9556360576 is ≥ `C_{50}` = 15.955636057592…. -/
def Record_k50 : Prop := Record 50 6 C50


noncomputable def C51 : ℝ := coeff 6 (3 / 4) [lg (11 / 10), lg (10500 / 6059), lg (5 / 1), lg (25 / 1), lg (492075 / 91)]


def Record_k51 : Prop := Record 51 6 C51


noncomputable def C52 : ℝ := coeff 6 (3 / 4) [lg (11 / 10), lg (10500 / 6077), lg (5 / 1), lg (25 / 1), lg (492075 / 91)]


def Record_k52 : Prop := Record 52 6 C52


noncomputable def C53 : ℝ := coeff 6 (2 / 3) [lg (11 / 10), lg (10500 / 6077), lg (5 / 1), lg (25 / 1), lg (492075 / 91)]

/-- Record `e142/_table/k53`: `r_{53}(N) ≥ N 2^{-(C_{53}+o(1)) (lg N)^{1/6}}`. The table value 15.6045564865 is ≥ `C_{53}` = 15.604556486483…. -/
def Record_k53 : Prop := Record 53 6 C53


noncomputable def C54 : ℝ := coeff 6 (2 / 3) [lg (11 / 10), lg (10500 / 6077), lg (5 / 1), lg (25 / 1), lg (1968300 / 383)]


def Record_k54 : Prop := Record 54 6 C54


noncomputable def C55 : ℝ := coeff 6 (2 / 3) [lg (11 / 10), lg (10500 / 6077), lg (5 / 1), lg (25 / 1), lg (1968300 / 383)]


def Record_k55 : Prop := Record 55 6 C55


noncomputable def C56 : ℝ := coeff 6 (2 / 3) [lg (11 / 10), lg (840 / 487), lg (5 / 1), lg (25 / 1), lg (2460375 / 482)]

/-- Record `e142/_table/k56`: `r_{56}(N) ≥ N 2^{-(C_{56}+o(1)) (lg N)^{1/6}}`. The table value 15.5788536549 is ≥ `C_{56}` = 15.578853654854…. -/
def Record_k56 : Prop := Record 56 6 C56


noncomputable def C57 : ℝ := coeff 6 (3 / 5) [lg (11 / 10), lg (840 / 487), lg (5 / 1), lg (25 / 1), lg (2460375 / 482)]

/-- Record `e142/_table/k57`: `r_{57}(N) ≥ N 2^{-(C_{57}+o(1)) (lg N)^{1/6}}`. The table value 15.3076755693 is ≥ `C_{57}` = 15.307675569286…. -/
def Record_k57 : Prop := Record 57 6 C57


noncomputable def C58 : ℝ := coeff 6 (3 / 5) [lg (11 / 10), lg (840 / 487), lg (4 / 1), lg (25 / 1), lg (2460375 / 482)]

/-- Record `e142/_table/k58`: `r_{58}(N) ≥ N 2^{-(C_{58}+o(1)) (lg N)^{1/6}}`. The table value 14.9315922155 is ≥ `C_{58}` = 14.931592215458…. -/
def Record_k58 : Prop := Record 58 6 C58


noncomputable def C59 : ℝ := coeff 6 (3 / 5) [lg (11 / 10), lg (840 / 487), lg (4 / 1), lg (25 / 1), lg (2460375 / 482)]

/-- Record `e142/_table/k59`: `r_{59}(N) ≥ N 2^{-(C_{59}+o(1)) (lg N)^{1/6}}`. The table value 14.9315922155 is ≥ `C_{59}` = 14.931592215458…. -/
def Record_k59 : Prop := Record 59 6 C59


noncomputable def C60 : ℝ := coeff 6 (3 / 5) [lg (11 / 10), lg (840 / 487), lg (4 / 1), lg (25 / 1), lg (4920750 / 973)]

/-- Record `e142/_table/k60`: `r_{60}(N) ≥ N 2^{-(C_{60}+o(1)) (lg N)^{1/6}}`. The table value 14.9288823492 is ≥ `C_{60}` = 14.928882349155…. -/
def Record_k60 : Prop := Record 60 6 C60


noncomputable def C61 : ℝ := coeff 6 (3 / 5) [lg (11 / 10), lg (840 / 487), lg (4 / 1), lg (25 / 1), lg (4920750 / 973)]

/-- Record `e142/_table/k61`: `r_{61}(N) ≥ N 2^{-(C_{61}+o(1)) (lg N)^{1/6}}`. The table value 14.9288823492 is ≥ `C_{61}` = 14.928882349155…. -/
def Record_k61 : Prop := Record 61 6 C61


noncomputable def C62 : ℝ := coeff 6 (3 / 5) [lg (11 / 10), lg (7800 / 4631), lg (4 / 1), lg (25 / 1), lg (820125 / 163)]

/-- Record `e142/_table/k62`: `r_{62}(N) ≥ N 2^{-(C_{62}+o(1)) (lg N)^{1/6}}`. The table value 14.8168002064 is ≥ `C_{62}` = 14.816800206396…. -/
def Record_k62 : Prop := Record 62 6 C62


noncomputable def C63 : ℝ := coeff 6 (4 / 7) [lg (11 / 10), lg (7800 / 4631), lg (4 / 1), lg (25 / 1), lg (820125 / 163)]

/-- Record `e142/_table/k63`: `r_{63}(N) ≥ N 2^{-(C_{63}+o(1)) (lg N)^{1/6}}`. The table value 14.6968030719 is ≥ `C_{63}` = 14.696803071859…. -/
def Record_k63 : Prop := Record 63 6 C63


noncomputable def C64 : ℝ := coeff 6 (1 / 2) [lg (11 / 10), lg (7800 / 4631), lg (4 / 1), lg (25 / 1), lg (820125 / 163)]

/-- Record `e142/_table/k64`: `r_{64}(N) ≥ N 2^{-(C_{64}+o(1)) (lg N)^{1/6}}`. The table value 14.3733350868 is ≥ `C_{64}` = 14.373335086756…. -/
def Record_k64 : Prop := Record 64 6 C64

end LeanProofs.E142.Table
