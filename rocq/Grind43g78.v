(* ================================================================= *)
(* Phase 75: CASCADE75 segments CASCADE75dy. *)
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
               Grind43g77.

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

Lemma CASCADE75dy : forall w,
  hsteps (HB [4632; 665; 159; 112; 20; 0] 7092 1 3505 (repeat (1, 2) 96065 ++ (501288, 2) :: (1, 1) :: repeat (1, 2) 1286286 ++ (763369, 2) :: (1, 1) :: repeat (1, 2) 10094394 ++ (328793021, 2) :: (1, 1) :: repeat (1, 2) 713880182 ++ (4318393645, 2) :: (1, 1) :: repeat (1, 2) 11637616593 ++ (363773521438, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1)
         (HB [4632; 665; 159; 112; 20; 0] 103157 1 195635 ((501288, 2) :: (1, 1) :: repeat (1, 2) 1286286 ++ (763369, 2) :: (1, 1) :: repeat (1, 2) 10094394 ++ (328793021, 2) :: (1, 1) :: repeat (1, 2) 713880182 ++ (4318393645, 2) :: (1, 1) :: repeat (1, 2) 11637616593 ++ (363773521438, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1).
Proof.
  intro w.
  replace 103157 with (7092 + 96065)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 195635 with (3505 + 2 * 96065)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 3582: M pop12 (96065,) *)
  apply (pop12 96065 [4632; 665; 159; 112; 20; 0] 7092 3505 ((501288, 2) :: (1, 1) :: repeat (1, 2) 1286286 ++ (763369, 2) :: (1, 1) :: repeat (1, 2) 10094394 ++ (328793021, 2) :: (1, 1) :: repeat (1, 2) 713880182 ++ (4318393645, 2) :: (1, 1) :: repeat (1, 2) 11637616593 ++ (363773521438, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1); closearith.
Qed.

(* CASCADE75dz: steps 3583-3638 of the CASCADE75 chain. *)
