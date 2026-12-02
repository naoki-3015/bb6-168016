Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 255). *)
Lemma NUM76X822 : 144130115 = 144130117 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
