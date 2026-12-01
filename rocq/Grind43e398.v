Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 457). *)
Lemma NUM75X1067 : 69744182 = 2 * 34872088 + 6.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
