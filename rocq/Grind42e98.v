Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 187). *)
Lemma NUM74X314 : 160223668 = 2 * 80111832 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
