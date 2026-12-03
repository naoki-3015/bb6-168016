Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 626). *)
Lemma NUM78X1946 : 406977646 = 406977647 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
