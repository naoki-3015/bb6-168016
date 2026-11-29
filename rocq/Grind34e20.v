Require Import Arith Lia.

(* NUM66X factored numeral identities (chunk 27). *)
Lemma NUM66X135 : 306631531 = 2 * 51480610 + 203670311.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
