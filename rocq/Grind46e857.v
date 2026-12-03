Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 787). *)
Lemma NUM78X4079 : 178158951 = 178158953 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
