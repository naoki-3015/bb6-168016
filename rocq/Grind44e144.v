Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 228). *)
Lemma NUM76X43 : 178813128 = 178813130 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
