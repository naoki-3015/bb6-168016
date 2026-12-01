Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 404). *)
Lemma NUM75X1790 : 101497913 = 2 * 2526108 + 96445697.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
