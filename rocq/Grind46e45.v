Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1038). *)
Lemma NUM78X3484 : 55574025 = 2 * 9063590 + 37446845.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
