Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 412). *)
Lemma NUM75X1825 : 96445691 = 2 * 5052222 + 86341247.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
