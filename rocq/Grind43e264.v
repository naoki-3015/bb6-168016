Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 336). *)
Lemma NUM75X66 : 150955748 = 150955750 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
