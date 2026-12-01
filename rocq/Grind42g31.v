(* ================================================================= *)
(* Phase 74: CASCADE74 segments CASCADE74be. *)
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
               Grind42g30.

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

Lemma CASCADE74be : forall w,
  hsteps (HB [26507; 14415; 3405; 2026; 258; 93; 50; 14; 5] 30619 1 3 (repeat (1, 2) 129236 ++ (459464, 2) :: (1, 1) :: repeat (1, 2) 1719854 ++ (1036833, 2) :: (1, 1) :: repeat (1, 2) 10147323 ++ (13923856, 2) :: (1, 1) :: repeat (1, 2) 55522238 ++ (82500695, 2) :: (1, 1) :: repeat (1, 2) 490281680 ++ (1536118026, 2) :: (1, 1) :: repeat (1, 2) 5868482479 ++ (145552024933, 2) :: (1, 1) :: repeat (1, 2) 314176153701 ++ (642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1)
         (HB [26507; 14415; 3405; 2026; 258; 93; 50; 14; 5] 159855 1 258475 ((459464, 2) :: (1, 1) :: repeat (1, 2) 1719854 ++ (1036833, 2) :: (1, 1) :: repeat (1, 2) 10147323 ++ (13923856, 2) :: (1, 1) :: repeat (1, 2) 55522238 ++ (82500695, 2) :: (1, 1) :: repeat (1, 2) 490281680 ++ (1536118026, 2) :: (1, 1) :: repeat (1, 2) 5868482479 ++ (145552024933, 2) :: (1, 1) :: repeat (1, 2) 314176153701 ++ (642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1).
Proof.
  intro w.
  replace 159855 with (30619 + 129236)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 258475 with (3 + 2 * 129236)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 1817: M pop12 (129236,) *)
  apply (pop12 129236 [26507; 14415; 3405; 2026; 258; 93; 50; 14; 5] 30619 3 ((459464, 2) :: (1, 1) :: repeat (1, 2) 1719854 ++ (1036833, 2) :: (1, 1) :: repeat (1, 2) 10147323 ++ (13923856, 2) :: (1, 1) :: repeat (1, 2) 55522238 ++ (82500695, 2) :: (1, 1) :: repeat (1, 2) 490281680 ++ (1536118026, 2) :: (1, 1) :: repeat (1, 2) 5868482479 ++ (145552024933, 2) :: (1, 1) :: repeat (1, 2) 314176153701 ++ (642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1); closearith.
Qed.

(* CASCADE74bf: steps 1818-1824 of the CASCADE74 chain. *)
