(* ================================================================= *)
(* Phase 75: CASCADE75 segments CASCADE75ky. *)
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
               Grind43g189.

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

Lemma CASCADE75ky : forall w,
  hsteps (HB [39245; 22488; 5455; 3518; 428; 57; 5] 69191 1 3 (repeat (1, 2) 626657 ++ (4127029, 2) :: (1, 1) :: repeat (1, 2) 33651804 ++ (1778890395, 2) :: (1, 1) :: repeat (1, 2) 3645774046 ++ (4206580135, 2) :: (1, 1) :: repeat (1, 2) 24707493404 ++ (314358534628, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1)
         (HB [39245; 22488; 5455; 3518; 428; 57; 5] 695848 1 1253317 ((4127029, 2) :: (1, 1) :: repeat (1, 2) 33651804 ++ (1778890395, 2) :: (1, 1) :: repeat (1, 2) 3645774046 ++ (4206580135, 2) :: (1, 1) :: repeat (1, 2) 24707493404 ++ (314358534628, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1).
Proof.
  intro w.
  replace 695848 with (69191 + 626657)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 1253317 with (3 + 2 * 626657)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 8701: M pop12 (626657,) *)
  apply (pop12 626657 [39245; 22488; 5455; 3518; 428; 57; 5] 69191 3 ((4127029, 2) :: (1, 1) :: repeat (1, 2) 33651804 ++ (1778890395, 2) :: (1, 1) :: repeat (1, 2) 3645774046 ++ (4206580135, 2) :: (1, 1) :: repeat (1, 2) 24707493404 ++ (314358534628, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1); closearith.
Qed.

(* CASCADE75kz: steps 8702-8757 of the CASCADE75 chain. *)
