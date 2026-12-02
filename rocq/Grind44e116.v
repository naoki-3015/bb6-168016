Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 202). *)
Lemma NUM76X1140 : 304025057 = 2 * 152012527 + 3.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
