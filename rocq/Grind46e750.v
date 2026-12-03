Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 690). *)
Lemma NUM78X3841 : 279428301 = 279428303 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
