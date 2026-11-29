Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 130). *)
Lemma NUM69X422 : 82212982 = S 82212981.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
