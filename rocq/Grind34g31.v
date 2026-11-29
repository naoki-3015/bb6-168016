(* ================================================================= *)
(* Phase 66: CASCADE66 segments CASCADE66bd. *)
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
               Grind34g30.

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

Lemma CASCADE66bd : forall w,
  hsteps (HB [68691; 44062; 6545; 895; 622; 112; 33; 19; 0] 21177 1 3 (repeat (1, 2) 189102 ++ (2524465, 2) :: (1, 1) :: repeat (1, 2) 5848804 ++ (11544772, 2) :: (1, 1) :: repeat (1, 2) 51480612 ++ (203670311, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1)
         (HB [68691; 44062; 6545; 895; 622; 112; 33; 19; 0] 210279 1 378207 ((2524465, 2) :: (1, 1) :: repeat (1, 2) 5848804 ++ (11544772, 2) :: (1, 1) :: repeat (1, 2) 51480612 ++ (203670311, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1).
Proof.
  intro w.
  replace 210279 with (21177 + 189102)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 378207 with (3 + 2 * 189102)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 1817: M pop12 (189102,) *)
  apply (pop12 189102 [68691; 44062; 6545; 895; 622; 112; 33; 19; 0] 21177 3 ((2524465, 2) :: (1, 1) :: repeat (1, 2) 5848804 ++ (11544772, 2) :: (1, 1) :: repeat (1, 2) 51480612 ++ (203670311, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1); closearith.
Qed.

(* CASCADE66be: steps 1818-1873 of the CASCADE66 chain. *)
