Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 94). *)
Lemma NUM69X578 : 218388370 = S 218388369.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
