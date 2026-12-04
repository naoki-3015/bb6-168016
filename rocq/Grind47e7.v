Require Import Arith Lia.

(* NUM79X factored numeral identities (chunk 15). *)
Lemma NUM79X12 : 11542991639998 = S 11542991639997.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
