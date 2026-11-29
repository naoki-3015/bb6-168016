Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 176). *)
Lemma NUM69X209 : 44856178 = 44856180 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
