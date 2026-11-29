Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 91). *)
Lemma NUM69X586 : 218388371 = S 218388370.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
