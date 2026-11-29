(* ================================================================= *)
(* Phase 66: CASCADE66 segments CASCADE66aw. *)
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
               Grind34g27.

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

Lemma CASCADE66aw : forall w,
  hsteps (HB [13679; 10149; 2123; 1070; 20] 20515 1 3 (repeat (1, 2) 94549 ++ (2902671, 2) :: (1, 1) :: repeat (1, 2) 5848804 ++ (11544772, 2) :: (1, 1) :: repeat (1, 2) 51480612 ++ (203670311, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1)
         (HB [13679; 10149; 2123; 1070; 20] 115064 1 189101 ((2902671, 2) :: (1, 1) :: repeat (1, 2) 5848804 ++ (11544772, 2) :: (1, 1) :: repeat (1, 2) 51480612 ++ (203670311, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1).
Proof.
  intro w.
  replace 115064 with (20515 + 94549)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 189101 with (3 + 2 * 94549)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 1510: M pop12 (94549,) *)
  apply (pop12 94549 [13679; 10149; 2123; 1070; 20] 20515 3 ((2902671, 2) :: (1, 1) :: repeat (1, 2) 5848804 ++ (11544772, 2) :: (1, 1) :: repeat (1, 2) 51480612 ++ (203670311, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1); closearith.
Qed.

(* CASCADE66ax: steps 1511-1566 of the CASCADE66 chain. *)
