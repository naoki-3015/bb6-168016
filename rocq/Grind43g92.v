(* ================================================================= *)
(* Phase 75: CASCADE75 segments CASCADE75ey. *)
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
               Grind43g91.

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

Lemma CASCADE75ey : forall w,
  hsteps (HB [16802; 3999; 2291; 421; 266; 40; 14; 5] 29198 1 34605 (repeat (1, 2) 113404 ++ (1236745, 2) :: (1, 1) :: repeat (1, 2) 3220082 ++ (3434204, 2) :: (1, 1) :: repeat (1, 2) 20952160 ++ (286888699, 2) :: (1, 1) :: repeat (1, 2) 713880182 ++ (4318393645, 2) :: (1, 1) :: repeat (1, 2) 11637616593 ++ (363773521438, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1)
         (HB [16802; 3999; 2291; 421; 266; 40; 14; 5] 142602 1 261413 ((1236745, 2) :: (1, 1) :: repeat (1, 2) 3220082 ++ (3434204, 2) :: (1, 1) :: repeat (1, 2) 20952160 ++ (286888699, 2) :: (1, 1) :: repeat (1, 2) 713880182 ++ (4318393645, 2) :: (1, 1) :: repeat (1, 2) 11637616593 ++ (363773521438, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1).
Proof.
  intro w.
  replace 142602 with (29198 + 113404)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 261413 with (34605 + 2 * 113404)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 4461: M pop12 (113404,) *)
  apply (pop12 113404 [16802; 3999; 2291; 421; 266; 40; 14; 5] 29198 34605 ((1236745, 2) :: (1, 1) :: repeat (1, 2) 3220082 ++ (3434204, 2) :: (1, 1) :: repeat (1, 2) 20952160 ++ (286888699, 2) :: (1, 1) :: repeat (1, 2) 713880182 ++ (4318393645, 2) :: (1, 1) :: repeat (1, 2) 11637616593 ++ (363773521438, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1); closearith.
Qed.

(* CASCADE75ez: steps 4462-4517 of the CASCADE75 chain. *)
