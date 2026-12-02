Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 243). *)
Lemma NUM76X408 : 169607744 = 169607745 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
