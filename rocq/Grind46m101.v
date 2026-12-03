Require Import Arith Lia.
Require Import Grind46h.
Lemma P78s33703 : 362533756 <= 428538069.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
