Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 620). *)
Lemma NUM78X4665 : 428538070 = S 428538069.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
