Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1060). *)
Lemma NUM78X3688 : 48945606 = 48945608 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
