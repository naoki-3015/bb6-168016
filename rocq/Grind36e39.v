Require Import Arith Lia.

(* NUM68X factored numeral identities (chunk 44). *)
Lemma NUM68X42 : 217482325 = 2 * 12594561 + 192293203.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
