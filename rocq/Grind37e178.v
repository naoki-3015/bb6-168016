Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 92). *)
Lemma NUM69X574 : 218388370 = 218388371 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
