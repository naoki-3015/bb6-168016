Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 102). *)
Lemma NUM74X977 : 1522816570 = 2 * 761408283 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
