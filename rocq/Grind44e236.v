Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 310). *)
Lemma NUM76X318 : 84803870 = 2 * 42401933 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
