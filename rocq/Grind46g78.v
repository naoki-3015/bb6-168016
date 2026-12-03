(* ================================================================= *)
(* Phase 78: CASCADE78 segments CASCADE78ea. *)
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
               Grind46s Grind46g77.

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

Lemma CASCADE78ea : forall w,
  hsteps (HB [1334341; 719690; 63583; 18851; 10733; 2195; 1123; 465; 304; 41; 14; 5] 183881 1 3 (repeat (1, 2) 2929195 ++ (3298411, 2) :: (1, 1) :: repeat (1, 2) 18025675 ++ (32299493, 2) :: (1, 1) :: repeat (1, 2) 119376740 ++ (319405512, 2) :: (1, 1) :: repeat (1, 2) 1509873968 ++ (55113604791, 2) :: (1, 1) :: repeat (1, 2) 116586680769 ++ (1942322597420, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1)
         (HB [1334341; 719690; 63583; 18851; 10733; 2195; 1123; 465; 304; 41; 14; 5] 3113076 1 5858393 ((3298411, 2) :: (1, 1) :: repeat (1, 2) 18025675 ++ (32299493, 2) :: (1, 1) :: repeat (1, 2) 119376740 ++ (319405512, 2) :: (1, 1) :: repeat (1, 2) 1509873968 ++ (55113604791, 2) :: (1, 1) :: repeat (1, 2) 116586680769 ++ (1942322597420, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1).
Proof.
  intro w.
  rewrite S78rea1.
  rewrite S78rea2.
  (* step 3835: M pop12 (2929195,) *)
  apply (pop12 2929195 [1334341; 719690; 63583; 18851; 10733; 2195; 1123; 465; 304; 41; 14; 5] 183881 3 ((3298411, 2) :: (1, 1) :: repeat (1, 2) 18025675 ++ (32299493, 2) :: (1, 1) :: repeat (1, 2) 119376740 ++ (319405512, 2) :: (1, 1) :: repeat (1, 2) 1509873968 ++ (55113604791, 2) :: (1, 1) :: repeat (1, 2) 116586680769 ++ (1942322597420, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1); exact S78rea3.
Qed.

(* CASCADE78eb: steps 3836-3841 of the CASCADE78 chain. *)
