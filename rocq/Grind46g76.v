(* ================================================================= *)
(* Phase 78: CASCADE78 segments CASCADE78dy. *)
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
               Grind46g75.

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

Lemma CASCADE78dy : forall w,
  hsteps (HB [63583; 18851; 10733; 2195; 1123; 465; 304; 41; 14; 5] 114700 1 124361 (repeat (1, 2) 604990 ++ (183882, 2) :: (1, 1) :: repeat (1, 2) 2929195 ++ (3298411, 2) :: (1, 1) :: repeat (1, 2) 18025675 ++ (32299493, 2) :: (1, 1) :: repeat (1, 2) 119376740 ++ (319405512, 2) :: (1, 1) :: repeat (1, 2) 1509873968 ++ (55113604791, 2) :: (1, 1) :: repeat (1, 2) 116586680769 ++ (1942322597420, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1)
         (HB [63583; 18851; 10733; 2195; 1123; 465; 304; 41; 14; 5] 719690 1 1334341 ((183882, 2) :: (1, 1) :: repeat (1, 2) 2929195 ++ (3298411, 2) :: (1, 1) :: repeat (1, 2) 18025675 ++ (32299493, 2) :: (1, 1) :: repeat (1, 2) 119376740 ++ (319405512, 2) :: (1, 1) :: repeat (1, 2) 1509873968 ++ (55113604791, 2) :: (1, 1) :: repeat (1, 2) 116586680769 ++ (1942322597420, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1).
Proof.
  intro w.
  replace 719690 with (114700 + 604990)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 1334341 with (124361 + 2 * 604990)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 3827: M pop12 (604990,) *)
  apply (pop12 604990 [63583; 18851; 10733; 2195; 1123; 465; 304; 41; 14; 5] 114700 124361 ((183882, 2) :: (1, 1) :: repeat (1, 2) 2929195 ++ (3298411, 2) :: (1, 1) :: repeat (1, 2) 18025675 ++ (32299493, 2) :: (1, 1) :: repeat (1, 2) 119376740 ++ (319405512, 2) :: (1, 1) :: repeat (1, 2) 1509873968 ++ (55113604791, 2) :: (1, 1) :: repeat (1, 2) 116586680769 ++ (1942322597420, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1); closearith.
Qed.

(* CASCADE78dz: steps 3828-3834 of the CASCADE78 chain. *)
