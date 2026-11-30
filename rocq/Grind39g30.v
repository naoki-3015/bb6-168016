(* ================================================================= *)
(* Phase 71: CASCADE71 segments CASCADE71an. *)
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
               Grind39e2 Grind39e3 Grind39e34 Grind39e4 Grind39e45 Grind39e5 Grind39e56 Grind39e6 Grind39e67 Grind39e7 Grind39e78 Grind39e79 Grind39e8 Grind39m1 Grind39m2 Grind39m3 Grind39g29.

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

Lemma CASCADE71an : forall w,
  hsteps (HB [2589186773; 1601251241; 221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 26923062600 1 52464894125 ((97507663414, 2) :: (1, 1) :: repeat (1, 2) 224257712448 ++ w) 1)
         (HB [52464894125; 26923062600; 2589186773; 1601251241; 221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 97507663413 1 3 (repeat (1, 2) 224257712448 ++ w) 1).
Proof.
  intro w.
  (* step 766: sTUP *)
  apply (hsteps_trans _ (HC [2589186773; 1601251241; 221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 26923062600 52464894124 2 ((97507663412, 2) :: (1, 1) :: repeat (1, 2) 224257712448 ++ w) 1)).
  {
    rewrite NUM71X168.
    rewrite NUM71X169.
    apply (sTUP [2589186773; 1601251241; 221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 26923062600 52464894125 97507663414 2 ((1, 1) :: repeat (1, 2) 224257712448 ++ w) 1); closearith.
  }
  (* step 767: hGRIND_even 26232447060 *)
  apply (hsteps_trans _ (HB [2589186773; 1601251241; 221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 26923062599 1 52464894124 ((2, 2) :: (97507663412, 2) :: (1, 1) :: repeat (1, 2) 224257712448 ++ w) 1)).
  {
    rewrite NUM71X170.
    rewrite NUM71X171.
    apply (hGRIND_even 26232447060 [2589186773; 1601251241; 221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 26923062599 ((97507663412, 2) :: (1, 1) :: repeat (1, 2) 224257712448 ++ w) 1); [exact P71u767 | exact P71s767].
  }
  (* step 768: P TUP2_1 *)
  apply (hsteps_trans _ (HC [26923062600; 2589186773; 1601251241; 221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 52464894124 1 2 ((97507663410, 2) :: (1, 1) :: repeat (1, 2) 224257712448 ++ w) 1)).
  {
    rewrite NUM71X172.
    rewrite NUM71X173.
    rewrite NUM71X174.
    apply (sTUP2_1 [2589186773; 1601251241; 221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 26923062599 52464894123 97507663412 ((1, 1) :: repeat (1, 2) 224257712448 ++ w) 1); closearith.
  }
  (* step 769: P TDN *)
  apply (hsteps_trans _ (HB [26923062600; 2589186773; 1601251241; 221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 52464894124 1 4 ((97507663410, 2) :: (1, 1) :: repeat (1, 2) 224257712448 ++ w) 1)).
  {
    apply (sTDN [26923062600; 2589186773; 1601251241; 221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 52464894124 ((97507663410, 2) :: (1, 1) :: repeat (1, 2) 224257712448 ++ w) 1).
  }
  (* step 770: sTUP *)
  apply (hsteps_trans _ (HC [26923062600; 2589186773; 1601251241; 221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 52464894124 3 2 ((97507663408, 2) :: (1, 1) :: repeat (1, 2) 224257712448 ++ w) 1)).
  {
    rewrite NUM71X175.
    apply (sTUP [26923062600; 2589186773; 1601251241; 221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 52464894124 4 97507663410 2 ((1, 1) :: repeat (1, 2) 224257712448 ++ w) 1); closearith.
  }
  (* step 771: CLEANG_even 48753831703 *)
  apply (hsteps_trans _ (HB [26923062600; 2589186773; 1601251241; 221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 52464894124 1 97507663412 ((2, 2) :: (1, 1) :: repeat (1, 2) 224257712448 ++ w) 1)).
  {
    rewrite NUM71X176.
    rewrite NUM71X177.
    apply (CLEANG_even 48753831703 [26923062600; 2589186773; 1601251241; 221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 52464894124 ((1, 1) :: repeat (1, 2) 224257712448 ++ w) 1); exact P71s771.
  }
  (* step 772: P TRANS2_1 *)
  rewrite NUM71X178.
  rewrite NUM71X179.
  rewrite NUM71X180.
  apply (sTRANS2_1 [26923062600; 2589186773; 1601251241; 221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 52464894124 97507663411 1 (repeat (1, 2) 224257712448 ++ w) 1); closearith.
Qed.

(* CASCADE71ao: steps 773-773 of the CASCADE71 chain. *)
