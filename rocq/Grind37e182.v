Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 96). *)
Lemma NUM69X273 : 156233217 = S 156233216.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
