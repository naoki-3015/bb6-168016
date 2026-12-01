Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 171). *)
Lemma NUM74X112 : 249067403 = 2 * 27761115 + 193545173.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
