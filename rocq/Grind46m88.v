Require Import Arith Lia.
Require Import Grind46h.
Lemma P78s293 : 754936981 <= 762235557.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
