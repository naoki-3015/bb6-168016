(* ================================================================= *)
(* Phase 66: CASCADE66 segments CASCADE66bt. *)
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
               Grind34g35.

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

Lemma CASCADE66bt : forall w,
  hsteps (HB [24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 44399 1 3 (repeat (1, 2) 174548 ++ (23130, 2) :: (1, 1) :: repeat (1, 2) 829314 ++ (109417, 2) :: (1, 1) :: repeat (1, 2) 5848804 ++ (11544772, 2) :: (1, 1) :: repeat (1, 2) 51480612 ++ (203670311, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1)
         (HB [24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 218947 1 349099 ((23130, 2) :: (1, 1) :: repeat (1, 2) 829314 ++ (109417, 2) :: (1, 1) :: repeat (1, 2) 5848804 ++ (11544772, 2) :: (1, 1) :: repeat (1, 2) 51480612 ++ (203670311, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1).
Proof.
  intro w.
  replace 218947 with (44399 + 174548)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 349099 with (3 + 2 * 174548)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 2496: M pop12 (174548,) *)
  apply (pop12 174548 [24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 44399 3 ((23130, 2) :: (1, 1) :: repeat (1, 2) 829314 ++ (109417, 2) :: (1, 1) :: repeat (1, 2) 5848804 ++ (11544772, 2) :: (1, 1) :: repeat (1, 2) 51480612 ++ (203670311, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1); closearith.
Qed.

(* CASCADE66bu: steps 2497-2503 of the CASCADE66 chain. *)
