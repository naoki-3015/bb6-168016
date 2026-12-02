Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 335). *)
Lemma NUM76X811 : 42614560 = 2 * 21307277 + 6.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
