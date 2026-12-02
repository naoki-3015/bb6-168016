Require Import Arith Lia.
Require Import Grind45h.
Lemma P77s20 : 107897972325 + 1 <= 116586680768.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
