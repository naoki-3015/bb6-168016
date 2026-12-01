Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 301). *)
Lemma NUM75X1730 : 247732359 = 2 * 123866178 + 3.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
