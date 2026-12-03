Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 513). *)
Lemma NUM78X1955 : 777332042 = 2 * 388666018 + 6.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
