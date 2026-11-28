(* ================================================================= *)
(* Phase 64: CASCADE64 segments CASCADE64cb. *)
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
               Grind32g41.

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

Lemma CASCADE64cb : forall w,
  hsteps (HB [11633; 1381; 225; 40; 14; 5] 21602 1 33329 (repeat (1, 2) 88992 ++ (2161486, 2) :: (1, 1) :: repeat (1, 2) 4911636 ++ (3270554, 2) :: (1, 1) :: repeat (1, 2) 34080801 ++ (74141868, 2) :: (1, 1) :: repeat (1, 2) 261712074 ++ (56957931, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)
         (HB [11633; 1381; 225; 40; 14; 5] 110594 1 211313 ((2161486, 2) :: (1, 1) :: repeat (1, 2) 4911636 ++ (3270554, 2) :: (1, 1) :: repeat (1, 2) 34080801 ++ (74141868, 2) :: (1, 1) :: repeat (1, 2) 261712074 ++ (56957931, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1).
Proof.
  intro w.
  replace 110594 with (21602 + 88992)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 211313 with (33329 + 2 * 88992)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 2600: M pop12 (88992,) *)
  apply (pop12 88992 [11633; 1381; 225; 40; 14; 5] 21602 33329 ((2161486, 2) :: (1, 1) :: repeat (1, 2) 4911636 ++ (3270554, 2) :: (1, 1) :: repeat (1, 2) 34080801 ++ (74141868, 2) :: (1, 1) :: repeat (1, 2) 261712074 ++ (56957931, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
Qed.

(* CASCADE64cc: steps 2601-2656 of the CASCADE64 chain. *)
