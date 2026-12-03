(* ================================================================= *)
(* Phase 78: CASCADE78 segments CASCADE78zb. *)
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
               Grind46g437.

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

Lemma CASCADE78zb : forall w,
  hsteps (HB [19437; 10310; 1492; 309; 225; 40; 14; 5] 32607 1 3 (repeat (1, 2) 121212 ++ (118864, 2) :: (1, 1) :: repeat (1, 2) 760933 ++ (2171509, 2) :: (1, 1) :: repeat (1, 2) 6272979 ++ (38456347, 2) :: (1, 1) :: repeat (1, 2) 81771080 ++ (914111614, 2) :: (1, 1) :: repeat (1, 2) 2364451470 ++ (41724974953, 2) :: (1, 1) :: repeat (1, 2) 94632153030 ++ (48377066484, 2) :: (1, 1) :: repeat (1, 2) 517453499164 ++ (417830148212, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1)
         (HB [19437; 10310; 1492; 309; 225; 40; 14; 5] 153819 1 242427 ((118864, 2) :: (1, 1) :: repeat (1, 2) 760933 ++ (2171509, 2) :: (1, 1) :: repeat (1, 2) 6272979 ++ (38456347, 2) :: (1, 1) :: repeat (1, 2) 81771080 ++ (914111614, 2) :: (1, 1) :: repeat (1, 2) 2364451470 ++ (41724974953, 2) :: (1, 1) :: repeat (1, 2) 94632153030 ++ (48377066484, 2) :: (1, 1) :: repeat (1, 2) 517453499164 ++ (417830148212, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1).
Proof.
  intro w.
  replace 153819 with (32607 + 121212)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 242427 with (3 + 2 * 121212)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 18072: M pop12 (121212,) *)
  apply (pop12 121212 [19437; 10310; 1492; 309; 225; 40; 14; 5] 32607 3 ((118864, 2) :: (1, 1) :: repeat (1, 2) 760933 ++ (2171509, 2) :: (1, 1) :: repeat (1, 2) 6272979 ++ (38456347, 2) :: (1, 1) :: repeat (1, 2) 81771080 ++ (914111614, 2) :: (1, 1) :: repeat (1, 2) 2364451470 ++ (41724974953, 2) :: (1, 1) :: repeat (1, 2) 94632153030 ++ (48377066484, 2) :: (1, 1) :: repeat (1, 2) 517453499164 ++ (417830148212, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1); closearith.
Qed.

(* CASCADE78zc: steps 18073-18079 of the CASCADE78 chain. *)
