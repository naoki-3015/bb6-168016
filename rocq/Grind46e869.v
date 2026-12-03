Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 798). *)
Lemma NUM78X4300 : 169807926 = 169807927 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
