(* ================================================================= *)
(* Phase 71: CASCADE71 segments CASCADE71al. *)
(* ================================================================= *)

Require Import List Bool Arith Lia ZArith.
Import ListNotations.
Require Import TM Sections Mirror TokenPass Recoord Era Esc Dev
               Grind Grind2 Grind3 Grind4 Grind5 Grind6 Grind7 Grind8
               Grind9 Grind10 Grind11 Grind12 Grind13 Grind14 Grind15
               Grind16 Grind17 Grind18 Grind19 Grind20 Grind21 Grind22
               Grind23 Grind24 Grind25 Grind26 Grind26a Grind26b
               Grind26c Grind26d Grind26e Grind26f Grind26g Grind27a
               Grind27b Grind27c Grind27d Grind27e Grind27f Grind27g
               Grind39e14 Grind39e15 Grind39e16 Grind39e17 Grind39e18 Grind39e19 Grind39e25 Grind39e26 Grind39e27 Grind39e28 Grind39e29 Grind39e30 Grind39e31 Grind39m4 Grind39m5 Grind39m6 Grind39g27.

(* Section equality: componentwise, arithmetic leaves by lia.      *)
Ltac sec_eq :=
  repeat (first [ solve [reflexivity] | solve [lia] | f_equal ]).

(* Closed-numeral arithmetic: literals >= 7426 are parsed as       *)
(* Nat.of_num_uint atoms, which lia cannot relate to variables;    *)
(* for purely closed <= goals the boolean check decides them.      *)
Ltac closearith :=
  first [ lia
        | cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc];
          try (rewrite !Nat.tail_mul_spec); nia ].

Lemma CASCADE71al : forall w,
  hsteps (HB [221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 1601251241 1 2589186773 ((690615540, 2) :: (1, 1) :: repeat (1, 2) 26232447061 ++ (97507663414, 2) :: (1, 1) :: repeat (1, 2) 224257712448 ++ w) 1)
         (HB [2589186773; 1601251241; 221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 690615539 1 3 (repeat (1, 2) 26232447061 ++ (97507663414, 2) :: (1, 1) :: repeat (1, 2) 224257712448 ++ w) 1).
Proof.
  intro w.
  (* step 758: sTUP *)
  apply (hsteps_trans _ (HC [221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 1601251241 2589186772 2 ((690615538, 2) :: (1, 1) :: repeat (1, 2) 26232447061 ++ (97507663414, 2) :: (1, 1) :: repeat (1, 2) 224257712448 ++ w) 1)).
  {
    rewrite NUM71X155.
    rewrite NUM71X156.
    apply (sTUP [221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 1601251241 2589186773 690615540 2 ((1, 1) :: repeat (1, 2) 26232447061 ++ (97507663414, 2) :: (1, 1) :: repeat (1, 2) 224257712448 ++ w) 1); closearith.
  }
  (* step 759: hGRIND_even 1294593384 *)
  apply (hsteps_trans _ (HB [221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 1601251240 1 2589186772 ((2, 2) :: (690615538, 2) :: (1, 1) :: repeat (1, 2) 26232447061 ++ (97507663414, 2) :: (1, 1) :: repeat (1, 2) 224257712448 ++ w) 1)).
  {
    rewrite NUM71X157.
    rewrite NUM71X158.
    apply (hGRIND_even 1294593384 [221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 1601251240 ((690615538, 2) :: (1, 1) :: repeat (1, 2) 26232447061 ++ (97507663414, 2) :: (1, 1) :: repeat (1, 2) 224257712448 ++ w) 1); [exact P71u759 | exact P71s759].
  }
  (* step 760: P TUP2_1 *)
  apply (hsteps_trans _ (HC [1601251241; 221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 2589186772 1 2 ((690615536, 2) :: (1, 1) :: repeat (1, 2) 26232447061 ++ (97507663414, 2) :: (1, 1) :: repeat (1, 2) 224257712448 ++ w) 1)).
  {
    rewrite NUM71X159.
    rewrite NUM71X160.
    rewrite NUM71X161.
    apply (sTUP2_1 [221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 1601251240 2589186771 690615538 ((1, 1) :: repeat (1, 2) 26232447061 ++ (97507663414, 2) :: (1, 1) :: repeat (1, 2) 224257712448 ++ w) 1); closearith.
  }
  (* step 761: P TDN *)
  apply (hsteps_trans _ (HB [1601251241; 221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 2589186772 1 4 ((690615536, 2) :: (1, 1) :: repeat (1, 2) 26232447061 ++ (97507663414, 2) :: (1, 1) :: repeat (1, 2) 224257712448 ++ w) 1)).
  {
    apply (sTDN [1601251241; 221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 2589186772 ((690615536, 2) :: (1, 1) :: repeat (1, 2) 26232447061 ++ (97507663414, 2) :: (1, 1) :: repeat (1, 2) 224257712448 ++ w) 1).
  }
  (* step 762: sTUP *)
  apply (hsteps_trans _ (HC [1601251241; 221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 2589186772 3 2 ((690615534, 2) :: (1, 1) :: repeat (1, 2) 26232447061 ++ (97507663414, 2) :: (1, 1) :: repeat (1, 2) 224257712448 ++ w) 1)).
  {
    rewrite NUM71X162.
    apply (sTUP [1601251241; 221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 2589186772 4 690615536 2 ((1, 1) :: repeat (1, 2) 26232447061 ++ (97507663414, 2) :: (1, 1) :: repeat (1, 2) 224257712448 ++ w) 1); closearith.
  }
  (* step 763: CLEANG_even 345307766 *)
  apply (hsteps_trans _ (HB [1601251241; 221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 2589186772 1 690615538 ((2, 2) :: (1, 1) :: repeat (1, 2) 26232447061 ++ (97507663414, 2) :: (1, 1) :: repeat (1, 2) 224257712448 ++ w) 1)).
  {
    rewrite NUM71X163.
    rewrite NUM71X164.
    apply (CLEANG_even 345307766 [1601251241; 221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 2589186772 ((1, 1) :: repeat (1, 2) 26232447061 ++ (97507663414, 2) :: (1, 1) :: repeat (1, 2) 224257712448 ++ w) 1); exact P71s763.
  }
  (* step 764: P TRANS2_1 *)
  rewrite NUM71X165.
  rewrite NUM71X166.
  rewrite NUM71X167.
  apply (sTRANS2_1 [1601251241; 221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 2589186772 690615537 1 (repeat (1, 2) 26232447061 ++ (97507663414, 2) :: (1, 1) :: repeat (1, 2) 224257712448 ++ w) 1); closearith.
Qed.

(* CASCADE71am: steps 765-765 of the CASCADE71 chain. *)
