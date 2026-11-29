Require Import Arith Lia.

(* NUM68X factored numeral identities (chunk 43). *)
Lemma NUM68X41 : 217482325 = 217482327 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
