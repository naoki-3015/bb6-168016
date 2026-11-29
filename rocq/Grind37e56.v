Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 149). *)
Lemma NUM69X18 : 65147334 = S 65147333.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
