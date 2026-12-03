Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 492). *)
Lemma NUM78X3716 : 857105824 = S 857105823.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
