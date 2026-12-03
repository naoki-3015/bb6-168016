Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 768). *)
Lemma NUM78X764 : 202961616 = 2 * 101480804 + 8.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
