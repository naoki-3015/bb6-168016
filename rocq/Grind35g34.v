(* ================================================================= *)
(* Phase 67: CASCADE67 segments CASCADE67ay. *)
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
               Grind35e2 Grind35e23 Grind35e34 Grind35e74 Grind35m2 Grind35m3 Grind35g33.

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

Lemma CASCADE67ay : forall w,
  hsteps (HB [397087; 220711; 48517; 25866; 3477; 449; 101; 53; 0] 2734385 1 4418511 ((8823503, 2) :: (1, 1) :: repeat (1, 2) 31111174 ++ (777219231, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)
         (HB [2734385; 397087; 220711; 48517; 25866; 3477; 449; 101; 53; 0] 4418510 1 8823502 (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 31111174 ++ (777219231, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1).
Proof.
  intro w.
  (* step 1324: sTUP *)
  apply (hsteps_trans _ (HC [397087; 220711; 48517; 25866; 3477; 449; 101; 53; 0] 2734385 4418510 2 ((8823501, 2) :: (1, 1) :: repeat (1, 2) 31111174 ++ (777219231, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X196.
    rewrite NUM67X197.
    apply (sTUP [397087; 220711; 48517; 25866; 3477; 449; 101; 53; 0] 2734385 4418511 8823503 2 ((1, 1) :: repeat (1, 2) 31111174 ++ (777219231, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
  }
  (* step 1325: hGRIND_even 2209253 *)
  apply (hsteps_trans _ (HB [397087; 220711; 48517; 25866; 3477; 449; 101; 53; 0] 2734384 1 4418510 ((2, 2) :: (8823501, 2) :: (1, 1) :: repeat (1, 2) 31111174 ++ (777219231, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X198.
    rewrite NUM67X199.
    apply (hGRIND_even 2209253 [397087; 220711; 48517; 25866; 3477; 449; 101; 53; 0] 2734384 ((8823501, 2) :: (1, 1) :: repeat (1, 2) 31111174 ++ (777219231, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); [exact P67u1325 | exact P67s1325].
  }
  (* step 1326: P TUP2_1 *)
  apply (hsteps_trans _ (HC [2734385; 397087; 220711; 48517; 25866; 3477; 449; 101; 53; 0] 4418510 1 2 ((8823499, 2) :: (1, 1) :: repeat (1, 2) 31111174 ++ (777219231, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X200.
    rewrite NUM67X201.
    rewrite NUM67X202.
    apply (sTUP2_1 [397087; 220711; 48517; 25866; 3477; 449; 101; 53; 0] 2734384 4418509 8823501 ((1, 1) :: repeat (1, 2) 31111174 ++ (777219231, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
  }
  (* step 1327: P TDN *)
  apply (hsteps_trans _ (HB [2734385; 397087; 220711; 48517; 25866; 3477; 449; 101; 53; 0] 4418510 1 4 ((8823499, 2) :: (1, 1) :: repeat (1, 2) 31111174 ++ (777219231, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    apply (sTDN [2734385; 397087; 220711; 48517; 25866; 3477; 449; 101; 53; 0] 4418510 ((8823499, 2) :: (1, 1) :: repeat (1, 2) 31111174 ++ (777219231, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1).
  }
  (* step 1328: sTUP *)
  apply (hsteps_trans _ (HC [2734385; 397087; 220711; 48517; 25866; 3477; 449; 101; 53; 0] 4418510 3 2 ((8823497, 2) :: (1, 1) :: repeat (1, 2) 31111174 ++ (777219231, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X203.
    apply (sTUP [2734385; 397087; 220711; 48517; 25866; 3477; 449; 101; 53; 0] 4418510 4 8823499 2 ((1, 1) :: repeat (1, 2) 31111174 ++ (777219231, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
  }
  (* step 1329: CLEANG_odd 4411747 *)
  rewrite NUM67X204.
  rewrite NUM67X205.
  replace (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 31111174 ++ (777219231, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) with ((1, 2) :: (1, 1) :: repeat (1, 2) 31111174 ++ (777219231, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) by sec_eq.
  apply (CLEANG_odd 4411747 [2734385; 397087; 220711; 48517; 25866; 3477; 449; 101; 53; 0] 4418510 ((1, 1) :: repeat (1, 2) 31111174 ++ (777219231, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); exact P67s1329.
Qed.

(* CASCADE67az: steps 1330-1330 of the CASCADE67 chain. *)
