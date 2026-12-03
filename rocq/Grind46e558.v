Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 517). *)
Lemma NUM78X1954 : 777332038 = 2 * 388666018 + 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
