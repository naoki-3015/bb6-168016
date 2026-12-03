Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 613). *)
Lemma NUM78X1626 : 445833801 = 445833800 + 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
