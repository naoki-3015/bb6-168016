Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 254). *)
Lemma NUM76X821 : 144130117 = 144130119 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
