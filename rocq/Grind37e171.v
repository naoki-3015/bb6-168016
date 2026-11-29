Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 86). *)
Lemma NUM69X447 : 295110072 = 295110074 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
