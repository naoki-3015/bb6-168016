(* ================================================================= *)
(* Phase 75: CASCADE75 segments CASCADE75fm. *)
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
               Grind43g101.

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

Lemma CASCADE75fm : forall w,
  hsteps (HB [5289; 901; 458; 35; 20; 0] 44806 1 81179 (repeat (1, 2) 295195 ++ (3152522, 2) :: (1, 1) :: repeat (1, 2) 7154081 ++ (10078199, 2) :: (1, 1) :: repeat (1, 2) 41904324 ++ (203080049, 2) :: (1, 1) :: repeat (1, 2) 713880182 ++ (4318393645, 2) :: (1, 1) :: repeat (1, 2) 11637616593 ++ (363773521438, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1)
         (HB [5289; 901; 458; 35; 20; 0] 340001 1 671569 ((3152522, 2) :: (1, 1) :: repeat (1, 2) 7154081 ++ (10078199, 2) :: (1, 1) :: repeat (1, 2) 41904324 ++ (203080049, 2) :: (1, 1) :: repeat (1, 2) 713880182 ++ (4318393645, 2) :: (1, 1) :: repeat (1, 2) 11637616593 ++ (363773521438, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1).
Proof.
  intro w.
  replace 340001 with (44806 + 295195)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 671569 with (81179 + 2 * 295195)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 4742: M pop12 (295195,) *)
  apply (pop12 295195 [5289; 901; 458; 35; 20; 0] 44806 81179 ((3152522, 2) :: (1, 1) :: repeat (1, 2) 7154081 ++ (10078199, 2) :: (1, 1) :: repeat (1, 2) 41904324 ++ (203080049, 2) :: (1, 1) :: repeat (1, 2) 713880182 ++ (4318393645, 2) :: (1, 1) :: repeat (1, 2) 11637616593 ++ (363773521438, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1); closearith.
Qed.

(* CASCADE75fn: steps 4743-4798 of the CASCADE75 chain. *)
