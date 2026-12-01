Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 157). *)
Lemma NUM74X705 : 414058955 = 2 * 56853261 + 300352433.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
